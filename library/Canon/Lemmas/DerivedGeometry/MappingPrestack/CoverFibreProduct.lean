import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.MappingPrestack.LocalizationHomology
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.FibreProduct

/-!
# A map to a fibre product from a square on homology

Let `p : A ⟶ X` and `q : A ⟶ Y` agree in `Z`.  Suppose that in homology `A` is the fibre product
of `X` and `Y` over `Z` and the difference map to `Z` is surjective.  If `X ⟶ Z` and the map of `A`
to the fibre product of algebras are surjective in positive degrees, the latter is surjective and
its kernel is acyclic.

## Main results

* `CommDGAlgCat.IsHomologySquare`: the hypothesis on homology, in terms of cycles.
* `CommDGAlgCat.isHomologySquare_of_cover`: a cover by two localisations.
* `CommDGAlgCat.IsHomologySquare.surjective_fibreLift`,
  `CommDGAlgCat.IsHomologySquare.exists_fibreLift_primitive`: surjectivity and acyclic kernel.
-/

universe u

open CategoryTheory DirectSum

noncomputable section

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A A' X Y Z : CommDGAlgCat.{u} k}

/-- In homology `A` is the fibre product of `X` and `Y` over `Z` and the difference map to `Z` is
surjective, in terms of cycles. -/
def IsHomologySquare (p : A ⟶ X) (q : A ⟶ Y) (u : X ⟶ Z) (v : Y ⟶ Z) : Prop :=
  ∀ m : ℤ, (∀ e ∈ homogeneousCycles Z m, ∃ x ∈ homogeneousCycles X m,
      ∃ y ∈ homogeneousCycles Y m,
        u.hom.toAlgHom x - v.hom.toAlgHom y - e ∈ homogeneousBoundaries Z m) ∧
    (∀ x ∈ homogeneousCycles X m, ∀ y ∈ homogeneousCycles Y m,
      u.hom.toAlgHom x - v.hom.toAlgHom y ∈ homogeneousBoundaries Z m →
      ∃ z ∈ homogeneousCycles A m, p.hom.toAlgHom z - x ∈ homogeneousBoundaries X m ∧
        q.hom.toAlgHom z - y ∈ homogeneousBoundaries Y m) ∧
    ∀ z ∈ homogeneousCycles A m, p.hom.toAlgHom z ∈ homogeneousBoundaries X m →
      q.hom.toAlgHom z ∈ homogeneousBoundaries Y m → z ∈ homogeneousBoundaries A m

/-- A cover by two localisations is such a square. -/
theorem isHomologySquare_of_cover {W : CommDGAlgCat.{u} k} {fa : A ⟶ W} {fb : A ⟶ Y} {j : W ⟶ X}
    {u : X ⟶ Z} {v : Y ⟶ Z} {a b : zeroCycles A}
    (hfa : ∀ m, IsHomologyLocalization fa a m) (hfb : ∀ m, IsHomologyLocalization fb b m)
    (hj : ∀ m, Function.Bijective (homologyModuleMap j m))
    (hju : ∀ m, IsHomologyLocalization (j ≫ u) (zeroCyclesMap fa b) m)
    (hcomm : (fa ≫ j) ≫ u = fb ≫ v) (hab : a + b - 1 ∈ zeroBoundaries A) :
    IsHomologySquare (fa ≫ j) fb u v := fun m =>
  ⟨fun _ he => exists_cycle_sub_of_cover (hfa m) (hfb m) (hj m) (hju m) hcomm hab he,
    fun _ hx _ hy h => exists_cycle_of_cover (hfa m) (hfb m) (hj m) (hju m) hcomm hab hx hy h,
    fun _ hz hx hy => mem_boundaries_of_cover (hfa m) (hfb m) (hj m) (hju m) hcomm hab hz hx hy⟩

namespace IsHomologySquare

variable {p : A ⟶ X} {q : A ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z} (h : IsHomologySquare p q u v)

include h in
/-- The square stays one when the algebra is replaced by one with the same homology. -/
theorem of_bijective {i : A ⟶ A'} {p' : A' ⟶ X} {q' : A' ⟶ Y} (hp : i ≫ p' = p) (hq : i ≫ q' = q)
    (hi : ∀ m, Function.Bijective (homologyModuleMap i m)) : IsHomologySquare p' q' u v := by
  subst hp hq
  refine fun m => ⟨(h m).1, fun x hx y hy hxy => ?_, fun z hz hzx hzy => ?_⟩
  · obtain ⟨z, hz, hzx, hzy⟩ := (h m).2.1 x hx y hy hxy
    exact ⟨_, map_mem_cycles i hz, hzx, hzy⟩
  · obtain ⟨w, hw⟩ := (hi m).2 (toHomologyModule A' m ⟨z, hz⟩)
    obtain ⟨w, rfl⟩ := toHomologyModule_surjective m w
    rw [homologyModuleMap_toHomologyModule, toHomologyModule_eq_iff] at hw
    have hwz (f : A' ⟶ X) (hf : f.hom.toAlgHom z ∈ homogeneousBoundaries X m) :
        (i ≫ f).hom.toAlgHom w.1 ∈ homogeneousBoundaries X m := by
      have := add_mem (map_mem_boundaries f hw) hf
      rwa [map_sub, sub_add_cancel] at this
    have hwy : (i ≫ q').hom.toAlgHom w.1 ∈ homogeneousBoundaries Y m := by
      have := add_mem (map_mem_boundaries q' hw) hzy
      rwa [map_sub, sub_add_cancel] at this
    have hw' := map_mem_boundaries i ((h m).2.2 w.1 w.2 (hwz p' hzx) hwy)
    simpa using sub_mem hw' hw

variable {hpq : p ≫ u = q ≫ v}
  (hu : ∀ n : ℕ, ∀ t ∈ Z.obj.deg ((n : ℤ) + 1),
    ∃ s ∈ X.obj.deg ((n : ℤ) + 1), u.hom.toAlgHom s = t)
  (hs : ∀ n : ℕ, ∀ t ∈ (fibreProduct u v).obj.deg ((n : ℤ) + 1),
    ∃ r ∈ A.obj.deg ((n : ℤ) + 1), (fibreLift p q hpq).hom.toAlgHom r = t)

include h hu hs in
/-- Every cycle of the fibre product is the image of a cycle. -/
theorem exists_cycle_lift (n : ℕ) {x : X.obj.carrier} {y : Y.obj.carrier}
    (hx : x ∈ homogeneousCycles X n) (hy : y ∈ homogeneousCycles Y n)
    (hxy : u.hom.toAlgHom x = v.hom.toAlgHom y) :
    ∃ z ∈ homogeneousCycles A n, p.hom.toAlgHom z = x ∧ q.hom.toAlgHom z = y := by
  obtain ⟨z, hz, ⟨w₁, hw₁, e₁⟩, ⟨w₂, hw₂, e₂⟩⟩ := (h n).2.1 x hx y hy (by
    rw [hxy, sub_self]
    exact zero_mem _)
  have hpqz : u.hom.toAlgHom (p.hom.toAlgHom z) = v.hom.toAlgHom (q.hom.toAlgHom z) :=
    congrArg (fun φ : A ⟶ Z => φ.hom.toAlgHom z) hpq
  have hcyc : u.hom.toAlgHom w₁ - v.hom.toAlgHom w₂ ∈ homogeneousCycles Z ((n : ℤ) + 1) := by
    refine ⟨sub_mem (u.hom.map_mem hw₁) (v.hom.map_mem hw₂), ?_⟩
    show Z.obj.d (u.hom.toAlgHom w₁ - v.hom.toAlgHom w₂) = 0
    rw [map_sub, ← u.hom.map_d, ← v.hom.map_d, e₁, e₂, map_sub, map_sub, hxy, hpqz, sub_self]
  obtain ⟨c₁, hc₁, c₂, hc₂, g, hg, eg⟩ := (h ((n : ℤ) + 1)).1 _ hcyc
  obtain ⟨g', hg', rfl⟩ := hu (n + 1) g (by push_cast; exact hg)
  push_cast at hg'
  let a := w₁ - c₁ + X.obj.d g'
  let b := w₂ - c₂
  have hab : u.hom.toAlgHom a = v.hom.toAlgHom b := by
    rw [← sub_eq_zero]
    simp only [a, b, map_sub, map_add, u.hom.map_d, eg]
    abel
  have ha : a ∈ X.obj.deg ((n : ℤ) + 1) :=
    add_mem (sub_mem hw₁ hc₁.1) (by simpa using X.obj.d_mem hg')
  obtain ⟨t, ht, et⟩ := hs n (fibreMk a b hab) (fibreMk_mem hab ha (sub_mem hw₂ hc₂.1))
  have etp : p.hom.toAlgHom t = a := congrArg (fibreFst u v).hom.toAlgHom et
  have etq : q.hom.toAlgHom t = b := congrArg (fibreSnd u v).hom.toAlgHom et
  refine ⟨z - A.obj.d t, sub_mem hz ⟨by simpa using A.obj.d_mem ht, A.obj.d_d t⟩, ?_, ?_⟩
  · rw [map_sub, p.hom.map_d, etp, map_add, map_sub, (mem_homogeneousCycles.1 hc₁).2,
      X.obj.d_d, sub_zero, add_zero, e₁, sub_sub_cancel]
  · rw [map_sub, q.hom.map_d, etq, map_sub, (mem_homogeneousCycles.1 hc₂).2, sub_zero, e₂,
      sub_sub_cancel]

include h hu hs in
/-- The map to the fibre product is surjective. -/
theorem surjective_fibreLift (hX : ∀ m < 0, X.obj.deg m = ⊥) (hY : ∀ m < 0, Y.obj.deg m = ⊥) :
    Function.Surjective (fibreLift p q hpq).hom.toAlgHom := by
  refine surjective_of_forall_mem _ fun m t ht => ?_
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · refine ⟨0, zero_mem _, ?_⟩
    rw [map_zero]
    exact (fibre_ext (((map_zero (fibreFst u v).hom.toAlgHom)).trans
      ((Submodule.mem_bot (R := k)).1 (hX m hm ▸ ht.1)).symm)
      (((map_zero (fibreSnd u v).hom.toAlgHom)).trans
        ((Submodule.mem_bot (R := k)).1 (hY m hm ▸ ht.2)).symm))
  · have hd : ∀ {B : CommDGAlgCat.{u} k}, (∀ m < 0, B.obj.deg m = ⊥) → ∀ {b : B.obj.carrier},
        b ∈ B.obj.deg 0 → b ∈ homogeneousCycles B (0 : ℕ) := fun {B} hB {b} hb =>
      ⟨hb, (Submodule.mem_bot (R := k)).1 (hB (-1) (by omega) ▸ B.obj.d_mem hb)⟩
    obtain ⟨z, hz, ezx, ezy⟩ := h.exists_cycle_lift hu hs 0 (hd hX ht.1) (hd hY ht.2) t.2
    exact ⟨z, hz.1, fibre_ext ezx ezy⟩
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = (n : ℤ) + 1 := ⟨(m - 1).toNat, by omega⟩
    exact hs n t ht

include h hu hs in
/-- The kernel of the map to the fibre product is acyclic. -/
theorem exists_fibreLift_primitive (hA : ∀ m < 0, A.obj.deg m = ⊥) {x : A.obj.carrier}
    (hx : (fibreLift p q hpq).hom.toAlgHom x = 0) (hdx : A.obj.d x = 0) :
    ∃ c, (fibreLift p q hpq).hom.toAlgHom c = 0 ∧ A.obj.d c = x := by
  refine exists_kernel_primitive _ (fun m a ha hfa hda => ?_) x hx hdx
  rcases lt_or_ge m 0 with hm | hm
  · obtain rfl : a = 0 := (Submodule.mem_bot (R := k)).1 (hA m hm ▸ ha)
    exact ⟨0, zero_mem _, map_zero _, map_zero _⟩
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  have hpa : p.hom.toAlgHom a = 0 := congrArg (fibreFst u v).hom.toAlgHom hfa
  have hqa : q.hom.toAlgHom a = 0 := congrArg (fibreSnd u v).hom.toAlgHom hfa
  obtain ⟨w, hw, rfl⟩ := (h n).2.2 a ⟨ha, hda⟩ (hpa ▸ zero_mem _) (hqa ▸ zero_mem _)
  obtain ⟨c, hc, hcp, hcq⟩ := h.exists_cycle_lift hu hs (n + 1)
    (x := p.hom.toAlgHom w) (y := q.hom.toAlgHom w)
    ⟨by push_cast; exact p.hom.map_mem hw, (p.hom.map_d w).symm.trans hpa⟩
    ⟨by push_cast; exact q.hom.map_mem hw, (q.hom.map_d w).symm.trans hqa⟩
    (congrArg (fun φ : A ⟶ Z => φ.hom.toAlgHom w) hpq)
  refine ⟨w - c, sub_mem hw (by simpa using hc.1), ?_, ?_⟩
  · refine fibre_ext ?_ ?_
    · show p.hom.toAlgHom (w - c) = 0
      rw [map_sub, hcp, sub_self]
    · show q.hom.toAlgHom (w - c) = 0
      rw [map_sub, hcq, sub_self]
  · rw [map_sub, (mem_homogeneousCycles.1 hc).2, sub_zero]

end IsHomologySquare

end CommDGAlgCat

end
