import Canon.Lemmas.DerivedGeometry.AnimatedDG.Conservative
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductFlat
import Canon.Lemmas.DerivedGeometry.Cells.SemifreeFactorization
import Canon.Lemmas.DerivedGeometry.MappingPrestack.CoverFibreProduct

/-!
# Gluing dg algebras along a common localisation

Let `u : X ⟶ Z` and `v : Y ⟶ Z` localise homology at cycles whose images add up to one.  Then
the difference map on homology is surjective, so, when `u` is surjective in positive degrees, the
resolution `R` of the fibre product has in homology the fibre product of the two.  If a cycle of
`R` becomes invertible in `X` and `v` localises homology at its image, then `R ⟶ X` localises
homology at it.

## Main results

* `CommDGAlgCat.exists_cycle_sub_of_add_eq_one`: the difference map is surjective.
* `DerivedGeometry.isHomologySquare_resolution`: homology of the resolved fibre product.
* `CommDGAlgCat.IsHomologySquare.isHomologyLocalization_fst`: the projections localise.
-/

universe u

open CategoryTheory DirectSum

noncomputable section

/-- When the images of two elements add up to one, so do combinations of images of their powers. -/
theorem RingHom.exists_mul_pow_add_mul_pow_eq_one {A B C : Type*} [CommRing A] [CommRing B]
    [CommRing C] (f : A →+* C) (g : B →+* C) {a : A} {b : B} (h : f a + g b = 1) (m n : ℕ) :
    ∃ x y, f (x * a ^ m) + g (y * b ^ n) = 1 := by
  obtain ⟨P, Q, hPQ⟩ := (show IsCoprime (Polynomial.X : Polynomial ℤ) (1 - Polynomial.X) from
    ⟨1, 1, by ring⟩).pow (m := m) (n := n)
  refine ⟨Polynomial.aeval a P, Polynomial.aeval (1 - b) Q, ?_⟩
  have ha : f (Polynomial.aeval a P) = Polynomial.aeval (f a) P :=
    (Polynomial.aeval_algHom_apply f.toIntAlgHom a P).symm
  have hb : g (Polynomial.aeval (1 - b) Q) = Polynomial.aeval (f a) Q := by
    refine (Polynomial.aeval_algHom_apply g.toIntAlgHom (1 - b) Q).symm.trans ?_
    rw [show g.toIntAlgHom (1 - b) = f a from by
      change g (1 - b) = f a
      rw [map_sub, map_one, ← h, add_sub_cancel_right]]
  have e := congrArg (Polynomial.aeval (f a)) hPQ
  rw [map_add, map_mul, map_mul, map_pow, map_pow, map_sub, map_one, Polynomial.aeval_X,
    show 1 - f a = g b from sub_eq_of_eq_add' h.symm] at e
  rw [map_mul, map_mul, map_pow, map_pow, ha, hb, e]

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A X Y Z : CommDGAlgCat.{u} k}

/-- The difference map of two localisations at elements whose images add up to one is
surjective on homology. -/
theorem exists_cycle_sub_of_add_eq_one {u : X ⟶ Z} {v : Y ⟶ Z} {c : zeroCycles X}
    {c' : zeroCycles Y} {q : ℤ} (hu : IsHomologyLocalization u c q)
    (hv : IsHomologyLocalization v c' q) (h : zeroCyclesMap u c + zeroCyclesMap v c' = 1)
    {e : Z.obj.carrier} (he : e ∈ homogeneousCycles Z q) :
    ∃ x ∈ homogeneousCycles X q, ∃ y ∈ homogeneousCycles Y q,
      u.hom.toAlgHom x - v.hom.toAlgHom y - e ∈ homogeneousBoundaries Z q := by
  obtain ⟨m, x, hx, hbx⟩ := hu.2.1 e he
  obtain ⟨n, y, hy, hby⟩ := hv.2.1 e he
  obtain ⟨a, b, hab⟩ := RingHom.exists_mul_pow_add_mul_pow_eq_one
    (zeroCyclesMap u).toRingHom (zeroCyclesMap v).toRingHom h m n
  refine ⟨x * a.1, mul_zeroCycle_mem_cycles hx a, -(y * b.1),
    neg_mem (mul_zeroCycle_mem_cycles hy b), ?_⟩
  have hab' : u.hom.toAlgHom ((c ^ m).1 * a.1) + v.hom.toAlgHom ((c' ^ n).1 * b.1) = 1 := by
    rw [mul_comm a, mul_comm b] at hab
    exact congrArg Subtype.val hab
  have h₁ := mul_zeroCycle_mem_boundaries hbx (zeroCyclesMap u a)
  have h₂ := mul_zeroCycle_mem_boundaries hby (zeroCyclesMap v b)
  convert neg_mem (add_mem h₁ h₂) using 1
  change _ = -((e * u.hom.toAlgHom (c.1 ^ m) - u.hom.toAlgHom x) * u.hom.toAlgHom a.1 +
    (e * v.hom.toAlgHom (c'.1 ^ n) - v.hom.toAlgHom y) * v.hom.toAlgHom b.1)
  rw [sub_mul, sub_mul, mul_assoc, mul_assoc, ← map_mul u.hom.toAlgHom,
    ← map_mul u.hom.toAlgHom, ← map_mul v.hom.toAlgHom, ← map_mul v.hom.toAlgHom,
    sub_add_sub_comm, ← mul_add]
  rw [show u.hom.toAlgHom (c.1 ^ m * a.1) + v.hom.toAlgHom (c'.1 ^ n * b.1) = 1 from hab']
  rw [mul_one, map_neg]
  abel

namespace IsHomologySquare

variable {p : A ⟶ X} {q : A ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z} (h : IsHomologySquare p q u v)

include h in
/-- The square may be read the other way round. -/
theorem symm : IsHomologySquare q p v u := by
  refine fun m => ⟨fun e he => ?_, fun y hy x hx hyx => ?_, fun z hz hy hx => (h m).2.2 z hz hx hy⟩
  · obtain ⟨x, hx, y, hy, hb⟩ := (h m).1 (-e) (neg_mem he)
    refine ⟨y, hy, x, hx, ?_⟩
    convert neg_mem hb using 1
    abel
  · obtain ⟨z, hz, hzx, hzy⟩ := (h m).2.1 x hx y hy (by simpa using neg_mem hyx)
    exact ⟨z, hz, hzy, hzx⟩

include h in
/-- When `v` localises homology at the image of a cycle of `A` that becomes invertible in `X`, the
map to `X` localises homology at the cycle. -/
theorem isHomologyLocalization_fst (hpq : p ≫ u = q ≫ v) {c : zeroCycles A}
    (hc : IsUnit (zeroCycleClass X (zeroCyclesMap p c))) {m : ℤ}
    (hv : IsHomologyLocalization v (zeroCyclesMap q c) m) : IsHomologyLocalization p c m := by
  have e : ∀ w, u.hom.toAlgHom (p.hom.toAlgHom w) = v.hom.toAlgHom (q.hom.toAlgHom w) := fun w =>
    congrArg (fun φ : A ⟶ Z => φ.hom.toAlgHom w) hpq
  refine ⟨hc, fun x hx => ?_, fun z hz hzp => ?_⟩
  · obtain ⟨N, y, hy, hb⟩ := hv.2.1 _ (map_mem_cycles u hx)
    have hx' := mul_zeroCycle_mem_cycles hx (zeroCyclesMap p (c ^ N))
    obtain ⟨z, hz, hzx, -⟩ := (h m).2.1 _ hx' y hy (by
      convert hb using 1
      change u.hom.toAlgHom (x * p.hom.toAlgHom (c.1 ^ N)) - _ =
        u.hom.toAlgHom x * v.hom.toAlgHom ((q.hom.toAlgHom c.1) ^ N) - _
      rw [map_mul, e, ← map_pow])
    refine ⟨N, z, hz, ?_⟩
    convert neg_mem hzx using 1
    rw [neg_sub]
    rfl
  · have hzv : v.hom.toAlgHom (q.hom.toAlgHom z) ∈ homogeneousBoundaries Z m := by
      rw [← e]
      exact map_mem_boundaries u hzp
    obtain ⟨N, hN⟩ := hv.2.2 _ (map_mem_cycles q hz) hzv
    refine ⟨N, (h m).2.2 _ (mul_zeroCycle_mem_cycles hz _) ?_ ?_⟩
    · rw [map_mul]
      exact mul_zeroCycle_mem_boundaries hzp (zeroCyclesMap p (c ^ N))
    · rw [map_mul]
      rwa [← map_pow] at hN

end IsHomologySquare

end CommDGAlgCat

namespace DerivedGeometry

open CommDGAlgCat

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X Y Z : CommDGAlgCat.{u} k}
  (u : X ⟶ Z) (v : Y ⟶ Z)

/-- The resolution of a fibre product of connective algebras along a map that is surjective in
positive degrees has in homology the fibre product, when the difference map is surjective. -/
theorem isHomologySquare_resolution (hX : ∀ m < 0, X.obj.deg m = ⊥)
    (hY : ∀ m < 0, Y.obj.deg m = ⊥)
    (hu : ∀ n : ℕ, ∀ t ∈ Z.obj.deg ((n : ℤ) + 1),
      ∃ s ∈ X.obj.deg ((n : ℤ) + 1), u.hom.toAlgHom s = t)
    (hdiff : ∀ m : ℤ, ∀ e ∈ homogeneousCycles Z m, ∃ x ∈ homogeneousCycles X m,
      ∃ y ∈ homogeneousCycles Y m,
        u.hom.toAlgHom x - v.hom.toAlgHom y - e ∈ homogeneousBoundaries Z m) :
    IsHomologySquare (resolutionProj (fibreProduct u v) ≫ fibreFst u v)
      (resolutionProj (fibreProduct u v) ≫ fibreSnd u v) u v := by
  let P := fibreProduct u v
  have hP : ∀ m : ℤ, m < 0 → ∀ t ∈ P.obj.deg m, t = 0 := fun m hm t ht =>
    fibre_ext (((Submodule.mem_bot (R := k)).1 (hX m hm ▸ ht.1)).trans (map_zero _).symm)
      (((Submodule.mem_bot (R := k)).1 (hY m hm ▸ ht.2)).trans (map_zero _).symm)
  have hπ := (isHomologyBijective_of_surjective (resolutionProj P)
    (surjective_resolutionProj P hP)
      (resolutionProj_exists_primitive P)).bijective_homologyModuleMap
  refine fun m => ⟨hdiff m, fun x hx y hy hxy => ?_, fun z hz hzx hzy => ?_⟩
  · obtain hm | ⟨n, rfl⟩ : m < 0 ∨ ∃ n : ℕ, m = n :=
      (lt_or_ge m 0).imp_right fun h => ⟨m.toNat, (Int.toNat_of_nonneg h).symm⟩
    · refine ⟨0, zero_mem _, ?_, ?_⟩
      · have h0 : x = 0 := (Submodule.mem_bot (R := k)).1 (hX m hm ▸ hx.1)
        rw [h0, map_zero, sub_zero]
        exact zero_mem _
      · have h0 : y = 0 := (Submodule.mem_bot (R := k)).1 (hY m hm ▸ hy.1)
        rw [h0, map_zero, sub_zero]
        exact zero_mem _
    obtain ⟨g, hg, hgd⟩ := hxy
    obtain ⟨g', hg', rfl⟩ := hu n g hg
    have hx' : x - X.obj.d g' ∈ homogeneousCycles X n :=
      sub_mem hx (homogeneousBoundaries_le_cycles _ ⟨g', hg', rfl⟩)
    have heq : u.hom.toAlgHom (x - X.obj.d g') = v.hom.toAlgHom y := by
      rw [map_sub, u.hom.map_d, hgd, sub_sub_cancel]
    let t : homogeneousCycles P n := ⟨fibreMk _ y heq, fibreMk_mem heq hx'.1 hy.1,
      fibre_ext (hx'.2.trans (map_zero _).symm) (hy.2.trans (map_zero _).symm)⟩
    obtain ⟨w, hw⟩ := (hπ n).2 (toHomologyModule P n t)
    obtain ⟨w, rfl⟩ := toHomologyModule_surjective _ w
    rw [homologyModuleMap_toHomologyModule, toHomologyModule_eq_iff] at hw
    refine ⟨w.1, w.2, ?_, ?_⟩
    · have := sub_mem (map_mem_boundaries (fibreFst u v) hw)
        (show X.obj.d g' ∈ homogeneousBoundaries X n from ⟨g', hg', rfl⟩)
      rw [map_sub] at this
      convert this using 1
      change _ = _ - (x - X.obj.d g') - X.obj.d g'
      simp only [sub_sub, sub_add_cancel]
      rfl
    · have := map_mem_boundaries (fibreSnd u v) hw
      rwa [map_sub] at this
  · obtain hm | ⟨n, rfl⟩ : m < 0 ∨ ∃ n : ℕ, m = n :=
      (lt_or_ge m 0).imp_right fun h => ⟨m.toNat, (Int.toNat_of_nonneg h).symm⟩
    · have h0 : z = 0 :=
        (Submodule.mem_bot (R := k)).1 ((isSemifree_semifreeResolution P).deg_eq_bot m hm ▸ hz.1)
      rw [h0]
      exact zero_mem _
    obtain ⟨a, ha, had⟩ := hzx
    obtain ⟨b, hb, hbd⟩ := hzy
    let π := (resolutionProj P).hom.toAlgHom
    have hz2 : u.hom.toAlgHom ((fibreFst u v).hom.toAlgHom (π z)) =
        v.hom.toAlgHom ((fibreSnd u v).hom.toAlgHom (π z)) :=
      mem_fibreCarrier.1 (π z).2
    have hcyc : u.hom.toAlgHom a - v.hom.toAlgHom b ∈ homogeneousCycles Z ((n : ℤ) + 1) := by
      refine ⟨sub_mem (u.hom.map_mem ha) (v.hom.map_mem hb), ?_⟩
      change Z.obj.d (u.hom.toAlgHom a - v.hom.toAlgHom b) = 0
      rw [map_sub, ← u.hom.map_d, ← v.hom.map_d, had, hbd, sub_eq_zero]
      exact hz2
    obtain ⟨x, hx, y, hy, g, hg, eg⟩ := hdiff _ _ hcyc
    obtain ⟨g', hg', rfl⟩ := hu (n + 1) g (by push_cast; exact hg)
    push_cast at hg'
    have heq : u.hom.toAlgHom (a - x + X.obj.d g') = v.hom.toAlgHom (b - y) := by
      rw [← sub_eq_zero, map_add, map_sub, map_sub, u.hom.map_d, eg]
      abel
    let w : P.obj.carrier := fibreMk _ _ heq
    have hw : w ∈ P.obj.deg ((n : ℤ) + 1) := fibreMk_mem heq
      (add_mem (sub_mem ha hx.1) (by simpa using X.obj.d_mem hg')) (sub_mem hb hy.1)
    have hbd' : π z ∈ homogeneousBoundaries P n := by
      refine ⟨w, hw, fibre_ext ?_ ?_⟩
      · change X.obj.d (a - x + X.obj.d g') = _
        rw [map_add, map_sub, X.obj.d_d, (mem_homogeneousCycles.1 hx).2, sub_zero, add_zero, had]
        rfl
      · change Y.obj.d (b - y) = _
        rw [map_sub, (mem_homogeneousCycles.1 hy).2, sub_zero, hbd]
        rfl
    refine (toHomologyModule_eq_zero_iff (⟨z, hz⟩ : homogeneousCycles _ (n : ℤ))).1
      ((hπ n).1 (Eq.trans ?_ (map_zero _).symm))
    rw [homologyModuleMap_toHomologyModule, toHomologyModule_eq_zero_iff]
    exact hbd'

end DerivedGeometry

end
